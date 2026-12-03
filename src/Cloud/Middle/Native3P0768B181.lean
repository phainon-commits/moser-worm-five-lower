import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B181
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨1269011737582848,[10, 1, 3, 4, 9, 6, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨17944749938640128,[6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨13834791833065216,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2617609446116608,[6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨22923646367937024,[9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10289403385161472,[6, 2, 7, 1, 8, 12, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3178381329424640,[2, 1, 11, 3, 4, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (768,26915,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26915,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (768,26915,4,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26915,4,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,26915,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨7493958123188480,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨26629207265034752,[9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8095516460414464,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨631090750056192,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10198413674303488,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1397454902771456,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6617092383045120,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10994860479113984,[2, 1, 8, 12, 4, 9, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨7493958123188480,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨26629207265034752,[9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8095516460414464,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨631090750056192,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10198413674303488,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1397454902771456,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6617092383045120,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10994860479113984,[2, 1, 8, 12, 4, 9, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (768,26916,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨7493958123188480,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨26629207265034752,[9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8095516460414464,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨631090750056192,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10198413674303488,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1397454902771456,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6617092383045120,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10994860479113984,[2, 1, 8, 12, 4, 9, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨7493958123188480,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨26629207265034752,[9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8095516460414464,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨631090750056192,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10198413674303488,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1397454902771456,[6, 2, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6617092383045120,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10994860479113984,[2, 1, 8, 12, 4, 9, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,26916,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,26922,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (768,26922,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,1,0),boxR03RRR,exactR03RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,26922,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR04RLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (768,26922,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR04RRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (768,26922,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,26922,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR05RLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,26922,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

theorem exactR06LLL : native3View.lookup (768,26922,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (768,26922,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR06LRL : native3View.lookup (768,26922,7,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,7,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (768,26922,8,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,8,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

theorem exactR06RLL : native3View.lookup (768,26922,9,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,9,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR06RRL : native3View.lookup (768,26922,10,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26922,10,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,26922,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (0,3) .done .done)))) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,26925,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR08RLL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR08RRL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (768,26925,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26925,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,26925,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 3]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR09RRL : native3View.lookup (768,26925,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26925,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,26925,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (768,26929,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26929,0,0),boxR10RRR,exactR10RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,26929,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR11RLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (768,26929,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26929,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 4, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR11RRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR11RRL : native3View.lookup (768,26929,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26929,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,26929,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12RLL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (768,26929,3,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26929,3,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12, 4]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,26929,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 5, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR13RRL : native3View.lookup (768,26929,4,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26929,4,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-18357953355256130,-17678029156913310),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,26929,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨19124244415955200,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10585595927474944,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨1369930880977152,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨40977822813520640,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR14LRR : native3View.lookup (768,26936,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26936,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨19124244415955200,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10585595927474944,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨1369930880977152,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨40977822813520640,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR14RRR : native3View.lookup (768,26936,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26936,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,26936,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨19124244415955200,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10585595927474944,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨1369930880977152,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨40977822813520640,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR15LRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (768,26936,2,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26936,2,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (768,26936,3,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26936,3,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨19124244415955200,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10585595927474944,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨1369930880977152,[6, 2, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨40977822813520640,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (768,26936,4,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26936,4,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,26936,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B181
