import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨2023308430572032,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨50237284601539072,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19797001005816832,[4, 6, 0, 7, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00LLR : native3View.lookup (638,1968,5,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1968,5,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,0) (.branch (1,3) .done .done) .done) .done)))) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 1, 11, 4, 6]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,1968,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR01LL : Box := [(9432317002704587,11790396253380733),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨54365851364885504,[7, 3, 1, 5, 4, 6, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2728917958042624,[0, 7, 3, 1, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10211577937791232,[10, 1, 11, 4, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1481837153092608,[7, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2436252646598144,[4, 0, 9, 7, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨833156977517824,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,11790396253380733),(258209677949038070,259978237387045180),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,11790396253380733),(258209677949038070,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(258209677949038070,259978237387045180),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨54365851364885504,[7, 3, 1, 5, 4, 6, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2728917958042624,[0, 7, 3, 1, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10211577937791232,[10, 1, 11, 4, 12, 0, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1481837153092608,[7, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2436252646598144,[4, 0, 9, 7, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨833156977517824,[6, 0, 9, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,11790396253380733),(258209677949038070,259978237387045180),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,1975,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(12969435878718806,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(6119317785085375,6799241983428195),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(12969435878718806,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6996342021120065,7534522176590839),(6119317785085375,6799241983428195),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(12969435878718806,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6119317785085375,6799241983428195),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR02RL : Box := [(12969435878718806,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6119317785085375,6799241983428195),(7534522176590839,8072702332061613),(0,1359848396685639),(0,2152720621883097)]

def boxR02RLL : Box := [(12969435878718806,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6119317785085375,6799241983428195),(7534522176590839,8072702332061613),(0,1359848396685639),(0,1076360310941548)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(12969435878718806,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6119317785085375,6799241983428195),(7534522176590839,8072702332061613),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR02RLR : native3View.lookup (638,2004,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2004,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(12969435878718806,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6119317785085375,6799241983428195),(7534522176590839,8072702332061613),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,2004,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(11790396253380733,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR03RL : Box := [(11790396253380733,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(7534522176590839,8072702332061613),(0,1359848396685639),(0,2152720621883097)]

def boxR03RLL : Box := [(11790396253380733,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(7534522176590839,8072702332061613),(0,1359848396685639),(0,1076360310941548)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(11790396253380733,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(7534522176590839,8072702332061613),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR03RLR : native3View.lookup (638,2005,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2005,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(11790396253380733,14148475504056880),(258209677949038070,259093957668041625),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(6799241983428195,8159090380113834),(7534522176590839,8072702332061613),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,2005,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(0,7074237752028440),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(0,7074237752028440),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR04LL : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(0,3537118876014220),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR04LRL : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (638,2007,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2007,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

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

def boxR04R : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(0,7074237752028440),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (638,2007,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,2007,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8072702332061613,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06LL : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨3024105297905152,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21655740330492928,[9, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19721598297417472,[7, 10, 1, 11, 5, 4, 6, 12, 0]⟩,(.cut 0 6 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal)) .terminal)⟩,⟨⟨15646838196880640,[6, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12009311915231744,[9, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(11790396253380733,14148475504056880),(259093957668041625,259978237387045180),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8072702332061613,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨3024105297905152,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21655740330492928,[9, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19721598297417472,[7, 10, 1, 11, 5, 4, 6, 12, 0]⟩,(.cut 0 6 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal)) .terminal)⟩,⟨⟨15646838196880640,[6, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12009311915231744,[9, 7, 10, 1, 11, 5, 4, 12, 0]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,2010,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,6996342021120065),(2719696793371278,5439393586742556),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,6996342021120065),(2719696793371278,5439393586742556),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,6996342021120065),(2719696793371278,4079545190056917),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨30098141947605504,[12, 9, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨27748023151136768,[0, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨14211428939185664,[7, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,6996342021120065),(4079545190056917,5439393586742556),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,6996342021120065),(2719696793371278,5439393586742556),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR07RL : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,6996342021120065),(2719696793371278,4079545190056917),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨30098141947605504,[12, 9, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨27748023151136768,[0, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨14211428939185664,[7, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,6996342021120065),(4079545190056917,5439393586742556),(7534522176590839,8072702332061613),(0,2719696793371278),(0,2152720621883097)]

def boxR07RRL : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,6996342021120065),(4079545190056917,5439393586742556),(7534522176590839,8072702332061613),(0,1359848396685639),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (638,2041,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2041,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(11790396253380733,14148475504056880),(259978237387045180,260862517106048735),(6189958033024885,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,6996342021120065),(4079545190056917,5439393586742556),(7534522176590839,8072702332061613),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,2041,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR08LL : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨45956843841270272,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨594567800880896,[4, 0, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10786113770743296,[7, 1, 11, 5, 6, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4142332468221696,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5614360104894208,[4, 0, 9, 7, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4963376051917568,[2, 1, 5, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨45956843841270272,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨594567800880896,[4, 0, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10786113770743296,[7, 1, 11, 5, 6, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4142332468221696,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5614360104894208,[4, 0, 9, 7, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4963376051917568,[2, 1, 5, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨45956843841270272,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨594567800880896,[4, 0, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10786113770743296,[7, 1, 11, 5, 6, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4142332468221696,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5614360104894208,[4, 0, 9, 7, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4963376051917568,[2, 1, 5, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (638,2062,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2062,0,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (638,2062,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR09LL : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨45956843841270272,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨594567800880896,[4, 0, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10786113770743296,[7, 1, 11, 5, 6, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4142332468221696,[1, 11, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5614360104894208,[4, 0, 9, 7, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4963376051917568,[2, 1, 5, 4, 12, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(11790396253380733,14148475504056880),(259978237387045180,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,2062,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨54691153990747392,[7, 3, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7279985242472960,[7, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5851330426895616,[4, 0, 9, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3398315466909952,[0, 9, 7, 3, 4]⟩,.terminal⟩,⟨⟨836808910902016,[0, 7, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨54691153990747392,[7, 3, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7279985242472960,[7, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5851330426895616,[4, 0, 9, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3398315466909952,[0, 9, 7, 3, 4]⟩,.terminal⟩,⟨⟨836808910902016,[0, 7, 3, 11, 4]⟩,.terminal⟩] (.branch (0,0) (.branch (0,1) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,2065,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨54691153990747392,[7, 3, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7279985242472960,[7, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5851330426895616,[4, 0, 9, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3398315466909952,[0, 9, 7, 3, 4]⟩,.terminal⟩,⟨⟨836808910902016,[0, 7, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨54691153990747392,[7, 3, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7279985242472960,[7, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5851330426895616,[4, 0, 9, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3398315466909952,[0, 9, 7, 3, 4]⟩,.terminal⟩,⟨⟨836808910902016,[0, 7, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,2065,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨54691153990747392,[7, 3, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7279985242472960,[7, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5851330426895616,[4, 0, 9, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3398315466909952,[0, 9, 7, 3, 4]⟩,.terminal⟩,⟨⟨836808910902016,[0, 7, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨54691153990747392,[7, 3, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7279985242472960,[7, 3, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5851330426895616,[4, 0, 9, 7, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3398315466909952,[0, 9, 7, 3, 4]⟩,.terminal⟩,⟨⟨836808910902016,[0, 7, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 11, 4, 6]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,2065,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 11, 4, 6, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR13RL : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13RLL : Box := [(16506554754733027,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (638,2068,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,2068,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 6]⟩,(.cut 4 7 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR14RLL : Box := [(16506554754733027,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (638,2068,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,2068,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(0,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15RLL : Box := [(16506554754733027,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (638,2068,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (638,2068,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(16506554754733027,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (638,2068,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,2068,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 6, 12]⟩,(.cut 4 8 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,2068,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B007
