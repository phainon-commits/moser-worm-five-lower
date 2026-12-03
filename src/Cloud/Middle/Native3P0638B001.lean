import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR00LLR : native3View.lookup (638,940,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,940,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (638,940,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,940,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (638,940,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,940,2,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(4716158501352293,7074237752028440),(247598321320995409,254672559073023850),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 3, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,940,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,4716158501352293),(240524083568966969,247598321320995409),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,994,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(0,4716158501352293),(240524083568966969,247598321320995409),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 11, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,994,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(226375608064910089,254672559073023850),(7074237752028440,10611356628042660),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03RRL : native3View.lookup (638,1041,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,1041,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(226375608064910089,254672559073023850),(7074237752028440,10611356628042660),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04LL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04LLL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (638,1041,1,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,1,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (638,1041,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04LRL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (638,1041,3,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,3,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04LRR : native3View.lookup (638,1041,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04RLL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (638,1041,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR04RRL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RRL : native3View.lookup (638,1041,6,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,6,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (638,1041,7,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,7,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (638,1041,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(226375608064910089,254672559073023850),(7074237752028440,10611356628042660),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (638,1041,8,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,8,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (638,1041,9,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,9,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 5, 4, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR05RLL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RLL : native3View.lookup (638,1041,10,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,10,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (638,1041,11,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,11,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR05RRL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RRL : native3View.lookup (638,1041,12,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,12,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

theorem exactR05RRR : native3View.lookup (638,1041,13,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1041,13,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,1041,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR06LL : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR06LRL : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR06LRL : native3View.lookup (638,1092,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1092,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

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

def boxR06R : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,1092,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(14148475504056880,16506554754733027),(247598321320995409,254672559073023850),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,1092,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨54974903334108416,[11, 4, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨11740776331673344,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨5341914372146176,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(9432317002704587,14148475504056880),(240524083568966969,247598321320995409),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (638,1161,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1161,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,14148475504056880),(247598321320995409,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (638,1161,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1161,2,0),boxR08RRR,exactR08RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (638,1161,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(226375608064910089,240524083568966969),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(226375608064910089,240524083568966969),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(226375608064910089,240524083568966969),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨54974903334108416,[11, 4, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨11740776331673344,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨5341914372146176,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(9432317002704587,14148475504056880),(226375608064910089,240524083568966969),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 5, 4, 6]⟩,(.cut 3 9 true (.side 3 true) (.cut 3 6 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(226375608064910089,240524083568966969),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,1161,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(226375608064910089,240524083568966969),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(226375608064910089,240524083568966969),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(226375608064910089,240524083568966969),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,1161,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨54974903334108416,[11, 4, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨11740776331673344,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨5341914372146176,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(9432317002704587,14148475504056880),(240524083568966969,247598321320995409),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(9432317002704587,14148475504056880),(247598321320995409,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (638,1161,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1161,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,1161,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨54974903334108416,[11, 4, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨11740776331673344,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨5341914372146176,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(9432317002704587,14148475504056880),(240524083568966969,247598321320995409),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 5, 4, 6]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(9432317002704587,14148475504056880),(247598321320995409,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (638,1161,4,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1161,4,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(240524083568966969,254672559073023850),(10611356628042660,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,1161,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 6, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (2,1) (.branch (1,1) .done .done) .done) .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨31405864384063744,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13019947459870464,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨24467906973454336,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2528303194437376,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨635572026102016,[0, 2, 1, 3, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (638,1186,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1186,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (638,1186,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1186,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨31405864384063744,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13019947459870464,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨24467906973454336,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2528303194437376,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨635572026102016,[0, 2, 1, 3, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,1186,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LLL : native3View.lookup (638,1186,2,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1186,2,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14LLR : native3View.lookup (638,1186,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1186,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨31405864384063744,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13019947459870464,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨24467906973454336,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2528303194437376,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨635572026102016,[0, 2, 1, 3, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (638,1186,4,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1186,4,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (638,1186,5,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1186,5,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨31405864384063744,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13019947459870464,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨24467906973454336,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2528303194437376,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨635572026102016,[0, 2, 1, 3, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,1186,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(226375608064910089,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 5, 4, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15RLL : native3View.lookup (638,1186,7,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1186,7,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15RLR : native3View.lookup (638,1186,8,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1186,8,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨31405864384063744,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13019947459870464,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨24467906973454336,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2528303194437376,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨635572026102016,[0, 2, 1, 3, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,1186,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B001
