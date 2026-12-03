import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) (.branch (1,1) .done .done) .done))

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (382,3901,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3901,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,3901,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR01L : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨16929160815071232,[4, 0, 9, 2, 5, 3, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16645579667913984,[6, 4, 7, 12, 0, 9, 8, 5, 3, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1321029888685824,[6, 4, 7, 0, 9, 8, 5, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2384560570494464,[6, 4, 7, 0, 9, 2, 10, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12482844216430848,[6, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨413441969389824,[0, 2, 5, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21880976909941760,[8, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,3902,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨16929160815071232,[4, 0, 9, 2, 5, 3, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16645579667913984,[6, 4, 7, 12, 0, 9, 8, 5, 3, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1321029888685824,[6, 4, 7, 0, 9, 8, 5, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2384560570494464,[6, 4, 7, 0, 9, 2, 10, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12482844216430848,[6, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨413441969389824,[0, 2, 5, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21880976909941760,[8, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,3902,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR03L : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨16929160815071232,[4, 0, 9, 2, 5, 3, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16645579667913984,[6, 4, 7, 12, 0, 9, 8, 5, 3, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1321029888685824,[6, 4, 7, 0, 9, 8, 5, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2384560570494464,[6, 4, 7, 0, 9, 2, 10, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12482844216430848,[6, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨413441969389824,[0, 2, 5, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21880976909941760,[8, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,3902,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(13598483966856391,14278408165199210),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨16929160815071232,[4, 0, 9, 2, 5, 3, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16645579667913984,[6, 4, 7, 12, 0, 9, 8, 5, 3, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1321029888685824,[6, 4, 7, 0, 9, 8, 5, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2384560570494464,[6, 4, 7, 0, 9, 2, 10, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12482844216430848,[6, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨413441969389824,[0, 2, 5, 3, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21880976909941760,[8, 3, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,3902,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR05L : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,3905,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (382,3905,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3905,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (382,3905,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3905,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(14278408165199210,14958332363542030),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (382,3905,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3905,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,3905,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR07LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR07LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (382,3919,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3919,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,1) .done .done))) .done))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (382,3919,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3919,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR07RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (382,3919,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3919,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (382,3919,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3919,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,3919,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (382,3919,4,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3919,4,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)) .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR08RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,1) .done .done) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,3919,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR09L : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR09LL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR09LLL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(8341792409797000,8610882487532388),(8159090380113834,8839014578456653),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(8341792409797000,8610882487532388),(8839014578456653,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR09LLR : native3View.lookup (382,3935,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3935,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,3935,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR10LL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR10LLL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(8341792409797000,8610882487532388),(8159090380113834,8839014578456653),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(8341792409797000,8610882487532388),(8839014578456653,9518938776799473),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR10LLR : native3View.lookup (382,3935,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3935,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,3935,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR11LL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(9518938776799473,10198862975142293),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR11LLL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(8341792409797000,8610882487532388),(9518938776799473,10198862975142293),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR11LLL : native3View.lookup (382,3935,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3935,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(8341792409797000,8610882487532388),(9518938776799473,10198862975142293),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR11LLR : native3View.lookup (382,3935,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3935,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR11LRL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR11LRL : native3View.lookup (382,3935,4,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3935,4,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(16998104958570488,17678029156913308),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR11LRR : native3View.lookup (382,3935,5,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3935,5,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR11RL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(9518938776799473,10198862975142293),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,3935,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR12LL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(9518938776799473,10198862975142293),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR12LRL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,3936,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(9518938776799473,10198862975142293),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR13LRL : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR13LRL : native3View.lookup (382,3936,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3936,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(8341792409797000,8610882487532388),(10198862975142293,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4126638688683256,4716158501352293),(127336279536511924,128220559255515479),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(8341792409797000,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,3936,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨32394236143577088,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23033981122606592,[6, 4, 7, 0, 2, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11225413531837696,[7, 0, 8, 2, 10, 1, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4158546647117568,[8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1245416592788992,[3, 1, 11, 6, 4, 7, 12, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,3987,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(0,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(0,3537118876014220),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨25117180323493120,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20585591956381184,[6, 4, 7, 0, 9, 2, 5, 3, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨15221603949999360,[7, 0, 8, 2, 10, 1, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9565652513881600,[3, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1567565294172672,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,3989,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B034
