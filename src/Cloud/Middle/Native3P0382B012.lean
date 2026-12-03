import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR00L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR00LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨29178411980580864,[4, 0, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨13719739002863616,[4, 0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨18575083355292160,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨412144034365696,[1, 11, 6, 4, 0, 8, 3]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10172215664825600,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR00LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (382,2437,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2437,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (382,2437,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2437,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR00RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨29178411980580864,[4, 0, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨13719739002863616,[4, 0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨18575083355292160,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨412144034365696,[1, 11, 6, 4, 0, 8, 3]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10172215664825600,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR00RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨29178411980580864,[4, 0, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨13719739002863616,[4, 0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨18575083355292160,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨412144034365696,[1, 11, 6, 4, 0, 8, 3]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10172215664825600,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR00RRR : native3View.lookup (382,2437,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2437,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,2437,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨29178411980580864,[4, 0, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨13719739002863616,[4, 0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨18575083355292160,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨412144034365696,[1, 11, 6, 4, 0, 8, 3]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10172215664825600,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨29178411980580864,[4, 0, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨13719739002863616,[4, 0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨18575083355292160,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨412144034365696,[1, 11, 6, 4, 0, 8, 3]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10172215664825600,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (382,2437,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2437,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨29178411980580864,[4, 0, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨13719739002863616,[4, 0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨18575083355292160,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨412144034365696,[1, 11, 6, 4, 0, 8, 3]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10172215664825600,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨29178411980580864,[4, 0, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨13719739002863616,[4, 0, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨18575083355292160,[2, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨412144034365696,[1, 11, 6, 4, 0, 8, 3]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10172215664825600,[4, 0, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (382,2437,4,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2437,4,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,2437,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨37613510526715648,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34444083511212288,[6, 4, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨37613510526715648,[6, 4, 7, 0, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34444083511212288,[6, 4, 0, 8, 3, 1]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,2438,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,2484,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨13554799138012160,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨58502794899915776,[6, 4, 12, 0, 2, 5, 3, 1]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,2828,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR05LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR05LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨1386743247117568,[0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨17141507390219264,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨25380414513105920,[11, 4, 7, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨28148928887485184,[0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR05LLR : native3View.lookup (382,2877,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2877,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨1386743247117568,[0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨17141507390219264,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨25380414513105920,[11, 4, 7, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨28148928887485184,[0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨1386743247117568,[0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨17141507390219264,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨25380414513105920,[11, 4, 7, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨28148928887485184,[0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,2877,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,1076360310941548)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨55615841184826112,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15162472134802432,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1279280718299392,[4, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,2886,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR07RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR07RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR07RRR : native3View.lookup (382,2963,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2963,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 4 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,2963,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨1057942107973120,[4, 0, 2, 5, 1, 11, 6]⟩,.terminal⟩,⟨⟨54959673689256448,[4, 0, 9, 2, 5, 1, 11, 6]⟩,.terminal⟩,⟨⟨16039978240698368,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨1057942107973120,[4, 0, 2, 5, 1, 11, 6]⟩,.terminal⟩,⟨⟨54959673689256448,[4, 0, 9, 2, 5, 1, 11, 6]⟩,.terminal⟩,⟨⟨16039978240698368,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR08RRL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR08RRL : native3View.lookup (382,3029,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3029,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨1057942107973120,[4, 0, 2, 5, 1, 11, 6]⟩,.terminal⟩,⟨⟨54959673689256448,[4, 0, 9, 2, 5, 1, 11, 6]⟩,.terminal⟩,⟨⟨16039978240698368,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,3029,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(5439393586742556,6119317785085375),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨50765421689936128,[6, 4, 0, 9, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨16557827605524224,[4, 0, 9, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨4734344742467584,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(6119317785085375,6799241983428195),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LRL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(6119317785085375,6799241983428195),(7534522176590839,8610882487532388),(5439393586742556,6119317785085375),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR09LRL : native3View.lookup (382,3108,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3108,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(6119317785085375,6799241983428195),(7534522176590839,8610882487532388),(6119317785085375,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨50765421689936128,[6, 4, 0, 9, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨16557827605524224,[4, 0, 9, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨4734344742467584,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨50765421689936128,[6, 4, 0, 9, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨16557827605524224,[4, 0, 9, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨4734344742467584,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,3108,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR10RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR10RRL : native3View.lookup (382,3160,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3160,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,3160,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR11RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR11RRL : native3View.lookup (382,3160,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3160,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 0 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,3160,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨2312566930895872,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨38335295276949248,[8, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31409731830082816,[6, 4, 7, 12, 0, 9, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR12LRL : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR12LRL : native3View.lookup (382,3213,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3213,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨2312566930895872,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨38335295276949248,[8, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31409731830082816,[6, 4, 7, 12, 0, 9, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨2312566930895872,[6, 4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨38335295276949248,[8, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31409731830082816,[6, 4, 7, 12, 0, 9, 2, 5, 1]⟩,.terminal⟩] (.branch (1,3) .done (.branch (2,3) (.branch (0,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,3213,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨63449336319885056,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7795305638471936,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨812952079570944,[4, 0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(7074237752028440,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR13RLL : Box := [(7074237752028440,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(6799241983428195,7479166181771014),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨63449336319885056,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7795305638471936,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨812952079570944,[4, 0, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(7074237752028440,9432317002704587),(125567720098504814,127336279536511924),(7074237752028440,8842797190035550),(7479166181771014,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR13RLR : native3View.lookup (382,3220,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3220,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(7074237752028440,9432317002704587),(125567720098504814,127336279536511924),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,3220,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(0,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14LLL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR14LLL : native3View.lookup (382,3256,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3256,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

theorem exactR14LLR : native3View.lookup (382,3256,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3256,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(7074237752028440,9432317002704587),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(7074237752028440,9432317002704587),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,3256,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,3289,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B012
